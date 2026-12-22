import Dot2223t10Data
import Dot10Rows1

namespace PrincipalNullity.FiniteChecks

theorem rowData10_3 : invRows10 3 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (3 : Fin 17)) := by
  decide +kernel

theorem colData10_3 : minorCols10 3 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 3) := by
  decide +kernel

theorem dotRow10_3 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 3) (minorCols10 j)).sum) % 101 =
      if (3 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_3 : ∀ j : Fin 17,
    minor10 3 j = QuotientModel.residueTable entries10 3 j := by
  decide +kernel

theorem rowData10_4 : invRows10 4 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (4 : Fin 17)) := by
  decide +kernel

theorem colData10_4 : minorCols10 4 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 4) := by
  decide +kernel

theorem dotRow10_4 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 4) (minorCols10 j)).sum) % 101 =
      if (4 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_4 : ∀ j : Fin 17,
    minor10 4 j = QuotientModel.residueTable entries10 4 j := by
  decide +kernel

theorem rowData10_5 : invRows10 5 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (5 : Fin 17)) := by
  decide +kernel

theorem colData10_5 : minorCols10 5 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 5) := by
  decide +kernel

theorem dotRow10_5 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 5) (minorCols10 j)).sum) % 101 =
      if (5 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_5 : ∀ j : Fin 17,
    minor10 5 j = QuotientModel.residueTable entries10 5 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks
