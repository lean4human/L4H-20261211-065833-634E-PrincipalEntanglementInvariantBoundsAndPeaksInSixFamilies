import Dot2223t10Data
import Dot10Rows5

namespace PrincipalNullity.FiniteChecks

theorem rowData10_15 : invRows10 15 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (15 : Fin 17)) := by
  decide +kernel

theorem colData10_15 : minorCols10 15 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 15) := by
  decide +kernel

theorem dotRow10_15 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 15) (minorCols10 j)).sum) % 101 =
      if (15 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_15 : ∀ j : Fin 17,
    minor10 15 j = QuotientModel.residueTable entries10 15 j := by
  decide +kernel

theorem rowData10_16 : invRows10 16 = List.ofFn
    (QuotientModel.natEntry QuotientWitness.f2223_t10.inverseEntries (16 : Fin 17)) := by
  decide +kernel

theorem colData10_16 : minorCols10 16 = List.ofFn
    (fun k : Fin 17 => QuotientModel.natEntry entries10 k 16) := by
  decide +kernel

theorem dotRow10_16 : ∀ j : Fin 17,
    ((List.zipWith (· * ·) (invRows10 16) (minorCols10 j)).sum) % 101 =
      if (16 : Fin 17) = j then 1 else 0 := by
  decide +kernel

theorem entryRow10_16 : ∀ j : Fin 17,
    minor10 16 j = QuotientModel.residueTable entries10 16 j := by
  decide +kernel
end PrincipalNullity.FiniteChecks
