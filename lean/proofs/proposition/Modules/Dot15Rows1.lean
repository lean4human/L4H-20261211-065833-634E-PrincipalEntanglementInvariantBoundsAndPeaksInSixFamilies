import Dot2223t15Matrices
import Dot14Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData15_0 : invRows15 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData15_0 : minorCols15 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 0) := by
  decide +kernel

theorem dotRow15_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 0) (minorCols15 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_0 : ∀ j : Fin 17,
    minor15 0 j = QuotientModel.residueTable entries15 0 j := by
  decide +kernel

theorem rowData15_1 : invRows15 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData15_1 : minorCols15 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 1) := by
  decide +kernel

theorem dotRow15_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 1) (minorCols15 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_1 : ∀ j : Fin 17,
    minor15 1 j = QuotientModel.residueTable entries15 1 j := by
  decide +kernel

theorem rowData15_2 : invRows15 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData15_2 : minorCols15 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 2) := by
  decide +kernel

theorem dotRow15_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 2) (minorCols15 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_2 : ∀ j : Fin 17,
    minor15 2 j = QuotientModel.residueTable entries15 2 j := by
  decide +kernel

theorem rowData15_3 : invRows15 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData15_3 : minorCols15 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 3) := by
  decide +kernel

theorem dotRow15_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 3) (minorCols15 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_3 : ∀ j : Fin 17,
    minor15 3 j = QuotientModel.residueTable entries15 3 j := by
  decide +kernel

theorem rowData15_4 : invRows15 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData15_4 : minorCols15 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 4) := by
  decide +kernel

theorem dotRow15_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 4) (minorCols15 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_4 : ∀ j : Fin 17,
    minor15 4 j = QuotientModel.residueTable entries15 4 j := by
  decide +kernel

theorem rowData15_5 : invRows15 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t15.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData15_5 : minorCols15 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries15 k 5) := by
  decide +kernel

theorem dotRow15_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows15 5) (minorCols15 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow15_5 : ∀ j : Fin 17,
    minor15 5 j = QuotientModel.residueTable entries15 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks

