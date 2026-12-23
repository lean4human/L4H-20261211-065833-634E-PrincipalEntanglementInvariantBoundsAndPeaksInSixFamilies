import Dot2223t10Data
import Dot10Rows4

namespace PrincipalNullity.FiniteChecks

theorem rowData10_12 : invRows10 12 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (12 : Fin 17)) := by
  decide +kernel

theorem colData10_12 : minorCols10 12 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 12) := by
  decide +kernel

theorem dotRow10_12 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 12) (minorCols10 j)).sum) % 101 =
      if (12 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_12 : ∀ j : Fin 17,
    minor10 12 j = QuotientModel.residueTable entries10 12 j := by
  decide +kernel

theorem rowData10_13 : invRows10 13 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (13 : Fin 17)) := by
  decide +kernel

theorem colData10_13 : minorCols10 13 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 13) := by
  decide +kernel

theorem dotRow10_13 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 13) (minorCols10 j)).sum) % 101 =
      if (13 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_13 : ∀ j : Fin 17,
    minor10 13 j = QuotientModel.residueTable entries10 13 j := by
  decide +kernel

theorem rowData10_14 : invRows10 14 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (14 : Fin 17)) := by
  decide +kernel

theorem colData10_14 : minorCols10 14 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 14) := by
  decide +kernel

theorem dotRow10_14 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 14) (minorCols10 j)).sum) % 101 =
      if (14 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_14 : ∀ j : Fin 17,
    minor10 14 j = QuotientModel.residueTable entries10 14 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks
