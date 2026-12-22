import Dot2223t15Matrices
import Dot15Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData15_6 : invRows15 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData15_6 : minorCols15 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 6) := by
  decide +kernel

theorem dotRow15_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 6) (minorCols15 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_6 : ∀ j : Fin 17,
    minor15 6 j = QuotientModel.residueTable entries15 6 j := by
  decide +kernel

theorem rowData15_7 : invRows15 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData15_7 : minorCols15 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 7) := by
  decide +kernel

theorem dotRow15_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 7) (minorCols15 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_7 : ∀ j : Fin 17,
    minor15 7 j = QuotientModel.residueTable entries15 7 j := by
  decide +kernel

theorem rowData15_8 : invRows15 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData15_8 : minorCols15 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 8) := by
  decide +kernel

theorem dotRow15_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 8) (minorCols15 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_8 : ∀ j : Fin 17,
    minor15 8 j = QuotientModel.residueTable entries15 8 j := by
  decide +kernel

theorem rowData15_9 : invRows15 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData15_9 : minorCols15 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 9) := by
  decide +kernel

theorem dotRow15_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 9) (minorCols15 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_9 : ∀ j : Fin 17,
    minor15 9 j = QuotientModel.residueTable entries15 9 j := by
  decide +kernel

theorem rowData15_10 : invRows15 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData15_10 : minorCols15 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 10) := by
  decide +kernel

theorem dotRow15_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 10) (minorCols15 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_10 : ∀ j : Fin 17,
    minor15 10 j = QuotientModel.residueTable entries15 10 j := by
  decide +kernel

theorem rowData15_11 : invRows15 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData15_11 : minorCols15 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 11) := by
  decide +kernel

theorem dotRow15_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 11) (minorCols15 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_11 : ∀ j : Fin 17,
    minor15 11 j = QuotientModel.residueTable entries15 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

