import Dot2223t17Matrices
import Dot16Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData17_0 : invRows17 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData17_0 : minorCols17 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 0) := by
  decide +kernel

theorem dotRow17_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 0) (minorCols17 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_0 : ∀ j : Fin 17,
    minor17 0 j = QuotientModel.residueTable entries17 0 j := by
  decide +kernel

theorem rowData17_1 : invRows17 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData17_1 : minorCols17 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 1) := by
  decide +kernel

theorem dotRow17_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 1) (minorCols17 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_1 : ∀ j : Fin 17,
    minor17 1 j = QuotientModel.residueTable entries17 1 j := by
  decide +kernel

theorem rowData17_2 : invRows17 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData17_2 : minorCols17 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 2) := by
  decide +kernel

theorem dotRow17_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 2) (minorCols17 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_2 : ∀ j : Fin 17,
    minor17 2 j = QuotientModel.residueTable entries17 2 j := by
  decide +kernel

theorem rowData17_3 : invRows17 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData17_3 : minorCols17 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 3) := by
  decide +kernel

theorem dotRow17_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 3) (minorCols17 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_3 : ∀ j : Fin 17,
    minor17 3 j = QuotientModel.residueTable entries17 3 j := by
  decide +kernel

theorem rowData17_4 : invRows17 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData17_4 : minorCols17 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 4) := by
  decide +kernel

theorem dotRow17_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 4) (minorCols17 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_4 : ∀ j : Fin 17,
    minor17 4 j = QuotientModel.residueTable entries17 4 j := by
  decide +kernel

theorem rowData17_5 : invRows17 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData17_5 : minorCols17 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 5) := by
  decide +kernel

theorem dotRow17_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 5) (minorCols17 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_5 : ∀ j : Fin 17,
    minor17 5 j = QuotientModel.residueTable entries17 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

