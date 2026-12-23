import Dot2223t17Matrices
import Dot17Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData17_6 : invRows17 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData17_6 : minorCols17 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 6) := by
  decide +kernel

theorem dotRow17_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 6) (minorCols17 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_6 : ∀ j : Fin 17,
    minor17 6 j = QuotientModel.residueTable entries17 6 j := by
  decide +kernel

theorem rowData17_7 : invRows17 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData17_7 : minorCols17 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 7) := by
  decide +kernel

theorem dotRow17_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 7) (minorCols17 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_7 : ∀ j : Fin 17,
    minor17 7 j = QuotientModel.residueTable entries17 7 j := by
  decide +kernel

theorem rowData17_8 : invRows17 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData17_8 : minorCols17 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 8) := by
  decide +kernel

theorem dotRow17_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 8) (minorCols17 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_8 : ∀ j : Fin 17,
    minor17 8 j = QuotientModel.residueTable entries17 8 j := by
  decide +kernel

theorem rowData17_9 : invRows17 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData17_9 : minorCols17 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 9) := by
  decide +kernel

theorem dotRow17_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 9) (minorCols17 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_9 : ∀ j : Fin 17,
    minor17 9 j = QuotientModel.residueTable entries17 9 j := by
  decide +kernel

theorem rowData17_10 : invRows17 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData17_10 : minorCols17 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 10) := by
  decide +kernel

theorem dotRow17_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 10) (minorCols17 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_10 : ∀ j : Fin 17,
    minor17 10 j = QuotientModel.residueTable entries17 10 j := by
  decide +kernel

theorem rowData17_11 : invRows17 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData17_11 : minorCols17 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 11) := by
  decide +kernel

theorem dotRow17_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 11) (minorCols17 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_11 : ∀ j : Fin 17,
    minor17 11 j = QuotientModel.residueTable entries17 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

