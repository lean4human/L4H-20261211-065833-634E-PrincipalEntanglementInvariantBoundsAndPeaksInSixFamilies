import Dot2223t15Matrices
import Dot15Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData15_12 : invRows15 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData15_12 : minorCols15 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 12) := by
  decide +kernel

theorem dotRow15_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 12) (minorCols15 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_12 : ∀ j : Fin 17,
    minor15 12 j = QuotientModel.residueTable entries15 12 j := by
  decide +kernel

theorem rowData15_13 : invRows15 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData15_13 : minorCols15 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 13) := by
  decide +kernel

theorem dotRow15_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 13) (minorCols15 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_13 : ∀ j : Fin 17,
    minor15 13 j = QuotientModel.residueTable entries15 13 j := by
  decide +kernel

theorem rowData15_14 : invRows15 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData15_14 : minorCols15 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 14) := by
  decide +kernel

theorem dotRow15_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 14) (minorCols15 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_14 : ∀ j : Fin 17,
    minor15 14 j = QuotientModel.residueTable entries15 14 j := by
  decide +kernel

theorem rowData15_15 : invRows15 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData15_15 : minorCols15 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 15) := by
  decide +kernel

theorem dotRow15_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 15) (minorCols15 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_15 : ∀ j : Fin 17,
    minor15 15 j = QuotientModel.residueTable entries15 15 j := by
  decide +kernel

theorem rowData15_16 : invRows15 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData15_16 : minorCols15 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 16) := by
  decide +kernel

theorem dotRow15_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 16) (minorCols15 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_16 : ∀ j : Fin 17,
    minor15 16 j = QuotientModel.residueTable entries15 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

