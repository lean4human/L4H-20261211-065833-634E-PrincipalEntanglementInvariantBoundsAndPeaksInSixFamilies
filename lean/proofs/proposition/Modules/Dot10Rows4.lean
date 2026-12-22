import Dot2223t10Data
import Dot10Rows3

namespace PrincipalNullity.FiniteChecks

theorem rowData10_9 : invRows10 9 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (9 : Fin 17)) := by
  decide +kernel

theorem colData10_9 : minorCols10 9 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 9) := by
  decide +kernel

theorem dotRow10_9 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 9) (minorCols10 j)).sum) % 101 =
      if (9 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_9 : ∀ j : Fin 17,
    minor10 9 j = QuotientModel.residueTable entries10 9 j := by
  decide +kernel

theorem rowData10_10 : invRows10 10 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (10 : Fin 17)) := by
  decide +kernel

theorem colData10_10 : minorCols10 10 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 10) := by
  decide +kernel

theorem dotRow10_10 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 10) (minorCols10 j)).sum) % 101 =
      if (10 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_10 : ∀ j : Fin 17,
    minor10 10 j = QuotientModel.residueTable entries10 10 j := by
  decide +kernel

theorem rowData10_11 : invRows10 11 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (11 : Fin 17)) := by
  decide +kernel

theorem colData10_11 : minorCols10 11 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 11) := by
  decide +kernel

theorem dotRow10_11 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 11) (minorCols10 j)).sum) % 101 =
      if (11 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_11 : ∀ j : Fin 17,
    minor10 11 j = QuotientModel.residueTable entries10 11 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks
