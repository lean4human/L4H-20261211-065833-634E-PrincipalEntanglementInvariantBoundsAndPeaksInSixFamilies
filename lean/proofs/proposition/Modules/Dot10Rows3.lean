import Dot2223t10Data
import Dot10Rows2

namespace PrincipalNullity.FiniteChecks

theorem rowData10_6 : invRows10 6 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (6 : Fin 17)) := by
  decide +kernel

theorem colData10_6 : minorCols10 6 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 6) := by
  decide +kernel

theorem dotRow10_6 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 6) (minorCols10 j)).sum) % 101 =
      if (6 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_6 : ∀ j : Fin 17,
    minor10 6 j = QuotientModel.residueTable entries10 6 j := by
  decide +kernel

theorem rowData10_7 : invRows10 7 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (7 : Fin 17)) := by
  decide +kernel

theorem colData10_7 : minorCols10 7 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 7) := by
  decide +kernel

theorem dotRow10_7 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 7) (minorCols10 j)).sum) % 101 =
      if (7 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_7 : ∀ j : Fin 17,
    minor10 7 j = QuotientModel.residueTable entries10 7 j := by
  decide +kernel

theorem rowData10_8 : invRows10 8 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (8 : Fin 17)) := by
  decide +kernel

theorem colData10_8 : minorCols10 8 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 8) := by
  decide +kernel

theorem dotRow10_8 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 8) (minorCols10 j)).sum) % 101 =
      if (8 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_8 : ∀ j : Fin 17,
    minor10 8 j = QuotientModel.residueTable entries10 8 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks
