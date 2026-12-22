import Dot2223t10Data

namespace PrincipalNullity.FiniteChecks

theorem rowData10_0 : invRows10 0 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (0 : Fin 17)) := by
  decide +kernel

theorem colData10_0 : minorCols10 0 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 0) := by
  decide +kernel

theorem dotRow10_0 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 0) (minorCols10 j)).sum) % 101 =
      if (0 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_0 : ∀ j : Fin 17,
    minor10 0 j = QuotientModel.residueTable entries10 0 j := by
  decide +kernel

theorem rowData10_1 : invRows10 1 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (1 : Fin 17)) := by
  decide +kernel

theorem colData10_1 : minorCols10 1 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 1) := by
  decide +kernel

theorem dotRow10_1 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 1) (minorCols10 j)).sum) % 101 =
      if (1 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_1 : ∀ j : Fin 17,
    minor10 1 j = QuotientModel.residueTable entries10 1 j := by
  decide +kernel

theorem rowData10_2 : invRows10 2 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (2 : Fin 17)) := by
  decide +kernel

theorem colData10_2 : minorCols10 2 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 2) := by
  decide +kernel

theorem dotRow10_2 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 2) (minorCols10 j)).sum) % 101 =
      if (2 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_2 : ∀ j : Fin 17,
    minor10 2 j = QuotientModel.residueTable entries10 2 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks
