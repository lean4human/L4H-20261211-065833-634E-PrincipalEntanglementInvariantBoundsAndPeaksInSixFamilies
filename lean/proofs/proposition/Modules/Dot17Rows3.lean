import Dot2223t17Matrices
import Dot17Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData17_12 : invRows17 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData17_12 : minorCols17 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 12) := by
  decide +kernel

theorem dotRow17_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 12) (minorCols17 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_12 : ∀ j : Fin 17,
    minor17 12 j = QuotientModel.residueTable entries17 12 j := by
  decide +kernel

theorem rowData17_13 : invRows17 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData17_13 : minorCols17 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 13) := by
  decide +kernel

theorem dotRow17_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 13) (minorCols17 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_13 : ∀ j : Fin 17,
    minor17 13 j = QuotientModel.residueTable entries17 13 j := by
  decide +kernel

theorem rowData17_14 : invRows17 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData17_14 : minorCols17 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 14) := by
  decide +kernel

theorem dotRow17_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 14) (minorCols17 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_14 : ∀ j : Fin 17,
    minor17 14 j = QuotientModel.residueTable entries17 14 j := by
  decide +kernel

theorem rowData17_15 : invRows17 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData17_15 : minorCols17 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 15) := by
  decide +kernel

theorem dotRow17_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 15) (minorCols17 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_15 : ∀ j : Fin 17,
    minor17 15 j = QuotientModel.residueTable entries17 15 j := by
  decide +kernel

theorem rowData17_16 : invRows17 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t17.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData17_16 : minorCols17 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries17 k 16) := by
  decide +kernel

theorem dotRow17_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows17 16) (minorCols17 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow17_16 : ∀ j : Fin 17,
    minor17 16 j = QuotientModel.residueTable entries17 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

